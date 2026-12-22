import Critical.TransitHeatUniformWidth
import Critical.TangentSlotWidth
import Critical.TransitWideScreen
import Critical.TransitHeatRareJet

/-! Choose the probe width for all three required terminal meshes before
choosing the cell enlargement. The unmodified base fixes the exponents. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {b : ℝ}



namespace Parameters
variable (p : Parameters α b β) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (B : ℝ)

def weightBound := ceiling (p.base φ).width.B

def probeSpan : ℝ :=
  max (max 1 (Gauge.slotWidth W φ (p.base φ) B (p.weightBound φ))) (max (Gauge.uniformWidth W φ (p.base φ) B zero_lt_one (p.weightBound φ))
    (max (Gauge.uniformWidth W φ (p.base φ).half B zero_lt_one (p.weightBound φ))
      (Gauge.uniformWidth W φ (p.base φ).half.half B zero_lt_one (p.weightBound φ))))

theorem probeSpan_pos : 0 < p.probeSpan φ W B := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))

def wideBase : Method p.referencePlan.setup :=
  { p.base φ with C := p.probeSpan φ W B, size := p.probeSpan_pos φ W B }

def heatSpread := 32*Collar.enlarge ((p.wideBase φ W B).separation φ (2+1) B)+1

theorem heatSpread_pos : 0 < p.heatSpread φ W B := add_pos (mul_pos (by norm_num)
  (zero_lt_one.trans_le (Collar.enlarge_ge ((p.wideBase φ W B).separation_pos φ (2+1) B))))
    zero_lt_one

def heatSeed : Plan β := plan p.positive p.tiny (p.heatSpread_pos φ W B)

def heatScheme : Method (p.heatSeed φ W B).setup :=
  slide p.positive p.tiny (p.wideBase φ W B) (p.heatSpread_pos φ W B)

theorem heatLoss : (p.heatSeed φ W B).setup.loss = p.readout.loss := by
  have he {l r : Modes.Loss} (h : l.K = r.K) (h' : l.p = r.p) : l = r := by
    cases l; cases r
    cases h; cases h'; rfl
  exact he ((plan_cost p.positive p.tiny (p.heatSpread_pos φ W B)).trans
    (plan_cost p.positive p.tiny zero_lt_one).symm) rfl

theorem heatWidth_nonneg : 0 ≤ (p.heatScheme φ W B).width.B :=
  le_trans (by norm_num) (p.heatScheme φ W B).width.wide

def heatCandidate (d : Direct.List) (n : ℕ) : Method (p.heatSeed φ W B).setup :=
  method (p.heatWidth_nonneg φ W B) d n (p.heatScheme φ W B)

theorem heatCandidate_ready (d : Direct.List) (n : ℕ) :
    (p.heatCandidate φ W B d n).ReadyBasis φ (2+1) B := by
  refine ⟨le_rfl,lt_add_one _,?_⟩
  intro w _ _ k y
  exact ((bank (p.heatWidth_nonneg φ W B) d n).list k).norm_le w y

theorem heatCandidate_localized (d : Direct.List) (n : ℕ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (p.heatCandidate φ W B d n).Localized r 1 (p.weightBound φ) :=
  common (p.heatWidth_nonneg φ W B) d n (p.heatScheme φ W B)

theorem heatCandidate_slot (d : Direct.List) (n : ℕ) :
    let m := p.heatCandidate φ W B d n
    Gauge.slotWidth W φ m B (p.weightBound φ) ≤ m.C := by
  intro m
  have h : (p.heatSeed φ W B).setup.loss.K = p.referencePlan.setup.loss.K :=
    (plan_cost p.positive p.tiny (p.heatSpread_pos φ W B)).trans
      (plan_cost p.positive p.tiny zero_lt_one).symm
  rw [Gauge.slotWidth_eq (m:=m) (v:=p.base φ) rfl rfl rfl rfl h]
  exact (le_max_right _ _).trans (le_max_left _ _)


theorem heatCandidate_exponent (d : Direct.List) (n : ℕ) :
    let m := p.heatCandidate φ W B d n
    Gauge.Board.frozenExponent (p.heatSeed φ W B) m.H (p.weightBound φ) =
      Gauge.Board.frozenExponent p.referencePlan (p.base φ).H (p.weightBound φ) := by
  intro m
  have h : (p.heatSeed φ W B).setup.loss.K = p.referencePlan.setup.loss.K :=
    (plan_cost p.positive p.tiny (p.heatSpread_pos φ W B)).trans
      (plan_cost p.positive p.tiny zero_lt_one).symm
  exact Gauge.signalExponent_eq (m:=m) (v:=p.base φ) rfl rfl rfl h

theorem heatCandidate_sensor (d : Direct.List) (n : ℕ) :
    let m := p.heatCandidate φ W B d n
    Gauge.sensorWidth W φ m B (p.weightBound φ) ≤ m.C :=
  (le_max_right _ _).trans (p.heatCandidate_slot φ W B d n)

end Parameters
end Critical.Shield.Alarm.Selection

