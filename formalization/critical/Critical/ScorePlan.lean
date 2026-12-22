import Critical.ScoreBasis

/-! Synchronize the layer budget across all clipping heights.
The kernel constant compensates exactly for the enlargement of the
dependency neighbourhood. The exponent in the local test never
changes with this enlargement or with the chosen finite table. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {D₀ : ℝ} {hb : 0 ≤ D₀} {d : Direct.List} {i : ℕ}



def normalization (β R : ℝ) :=
  (2*R+1)^4 * (2+2*ScreenCount.traceConstant/(5*β)) + 1

theorem normalization_pos (hβ : 0 < β) (R : ℝ) : 0 < normalization β R := by
  have hc := ScreenCount.traceConstant_nonneg
  unfold normalization
  positivity


def plan (hβ : 0 < β) (hu : β ≤ 1/100000000) {R : ℝ} (hR : 0 < R) : Plan β where
  beta := hβ
  short := by linarith
  δ := β/2
  pos := half_pos hβ
  small := by linarith
  g := β
  ratio := hβ
  step := by linarith
  M := 24
  amp := le_rfl
  K := (normalization (β/2) R)⁻¹
  p := 83
  R := R
  kernel := inv_pos.mpr (normalization_pos (half_pos hβ) R)
  spread := hR

variable (hβ : 0 < β) (hu : β ≤ 1/100000000)

theorem plan_cost {R : ℝ} (hR : 0 < R) :
    (plan hβ hu hR).setup.loss.K = max 1 (1+6/Real.log (1+β)) := by
  change max ((normalization (β/2) R)⁻¹ * normalization (β/2) R) _ = _
  rw [inv_mul_cancel₀ (normalization_pos (half_pos hβ) R).ne',max_eq_right (le_max_left _ _)]
  rfl

/-- Reducing the spectral gap by a factor of two preserves the strict
screening inequality with the original choice of the test radius. -/
theorem reduced_margin {k : ℝ}
    (h : k*(8*(10*β)*(2*Shield.Frozen.margin 104+1)) < 1) :
    k*(8*(10*(β/2))*(2*Shield.Frozen.margin 104+1)) < 1 := by
  linarith only [h]

def slide (m : Method (plan hβ hu zero_lt_one).setup) {R : ℝ} (hR : 0 < R) :
    Method (plan hβ hu hR).setup :=
  ⟨⟨m.D,m.moment,m.width⟩,m.d,m.probes,m.C,m.size,m.H,m.pos⟩

theorem slide_price (m : Method (plan hβ hu zero_lt_one).setup) {R : ℝ} (hR : 0 < R) :
    Gauge.crudePrice (slide hβ hu m hR) = Gauge.crudePrice m := by
  rw [Gauge.crudePrice,Gauge.crudePrice,Gauge.historyExponent,Gauge.historyExponent,
    plan_cost,plan_cost]
  rfl

include hβ hu in
theorem make (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hT : TalentiSharpSobolev4) :
    ∃ H ≥ 0, ∀ B : ℝ, 0 < B → ∃ (s : Seed.Plan β) (m : Method s.setup),
      β ≤ 10*s.δ ∧ s.δ ≤ β ∧ Nonempty (Family m) ∧ 103 < m.H ∧
      m.ReadyBasis φ (2+1) B ∧ Gauge.crudePrice m + 2 ≤ H ∧
      Screens W φ m 2 B (Gauge.crudePrice m + 13) := by
  let b : Bank := {m := 1, list := fun _ => pulse φ}
  let m := b.method (control (plan hβ hu zero_lt_one).setup).some (Density.normalize φ)
    zero_lt_one (show (0:ℝ) < 104 by norm_num)
  refine ⟨|Gauge.crudePrice m|+2,by positivity,?_⟩
  intro B hB
  let R := 32*Collar.enlarge (m.separation φ (2+1) B)+1
  have hR : 0 < R := add_pos (mul_pos (by norm_num)
    (zero_lt_one.trans_le (Collar.enlarge_ge (m.separation_pos φ (2+1) B)))) zero_lt_one
  have hr : (slide hβ hu m hR).ReadyBasis φ (2+1) B := by
    refine ⟨le_rfl,lt_add_one _,?_⟩
    intro w _ _ k y
    exact (b.list k).norm_le w y
  obtain ⟨a,ha,hr',he,g,hs⟩ := replace W hT hB hu (half_le_self hβ.le) le_rfl hr
  refine ⟨plan hβ hu hR,a,?_,half_le_self hβ.le,g,?_,hr',?_,hs⟩
  · change β ≤ 10*(β/2)
    linarith
  · rw [ha]
    change (103:ℝ) < 104
    norm_num
  · rw [he,slide_price]
    exact add_le_add_right (le_abs_self _) _

end Critical.Shield.Alarm.Selection

