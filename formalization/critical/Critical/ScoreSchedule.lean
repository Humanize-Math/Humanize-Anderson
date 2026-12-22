import Critical.ScorePlan
import Critical.ReadoutLocal

/-! A common physical and readout schedule. The damping order,
microscopic gap, interpolation order, comparison scale, and
polynomial loss are selected before the clipping height. -/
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
open Method.Vary
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {b : ℝ}


structure Parameters (α b β : ℝ) : Prop where
  rate : 0 < α
  upper : 20*α ≤ 1
  intermediate : 0 < b
  margin : 100*b < α
  positive : 0 < β
  tiny : β ≤ 1/100000000
  stopping : β < b/1000000

theorem parameters (hα : 0 < α) (ha : 20*α ≤ 1) (hb : 0 < b) (hu : 100*b < α) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), Parameters α b β := by
  filter_upwards [self_mem_nhdsWithin,
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100000000)),
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (gt_mem_nhds (by positivity : 0 < b/1000000))] with β hβ hs ht
  exact ⟨hα,ha,hb,hu,hβ,hs,ht⟩

namespace Parameters
variable (p : Parameters α b β)

def schedule : Readout.Schedule (α/2) where
  n := 16002
  b := b
  β := β
  ι := β/2000
  positive := div_pos p.positive (by norm_num)
  damping := by linarith only [p.positive]
  intermediate := by linarith only [p.stopping,p.intermediate]
  margin := by linarith only [p.intermediate,p.stopping,p.margin]

def referencePlan := plan p.positive p.tiny zero_lt_one

def readout : LocalPlan (α/2) where
  s := p.schedule
  upper := by change b ≤ 1; linarith only [p.margin,p.upper]
  stopping := by
    change 8*β < (b/10000)/2
    linarith only [p.intermediate,p.stopping]
  damping := by
    change 40*(β/2000) < (β/10)/4
    linarith only [p.positive]
  order := by
    change 8*β < ((↑(16002:ℕ):ℝ)-1)*(β/2000)
    push_cast
    linarith only [p.positive]
  loss := p.referencePlan.setup.loss
  δ := β/2
  gap := half_pos p.positive
  C := p.referencePlan.setup.C
  large := p.referencePlan.setup.large
  power := 63

variable (φ : UnitTorusMollifier) (B : ℝ)

def base : Method p.referencePlan.setup :=
  let b₀ : Bank := {m := 1, list := fun _ => pulse φ}
  b₀.method (control p.referencePlan.setup).some (Density.normalize φ)
    zero_lt_one (show (0:ℝ) < 104 by norm_num)

def spread := 32*Collar.enlarge ((p.base φ).separation φ (2+1) B)+1

theorem spread_pos : 0 < p.spread φ B := add_pos (mul_pos (by norm_num)
  (zero_lt_one.trans_le (Collar.enlarge_ge ((p.base φ).separation_pos φ (2+1) B)))) zero_lt_one

def seed : Plan β := plan p.positive p.tiny (p.spread_pos φ B)

def scheme : Method (p.seed φ B).setup :=
  slide p.positive p.tiny (p.base φ) (p.spread_pos φ B)

theorem loss : (p.seed φ B).setup.loss = p.readout.loss := by
  have he {l r : Modes.Loss} (h : l.K = r.K) (h' : l.p = r.p) : l = r := by
    cases l; cases r
    cases h; cases h'; rfl
  exact he ((plan_cost p.positive p.tiny (p.spread_pos φ B)).trans
    (plan_cost p.positive p.tiny zero_lt_one).symm) rfl

theorem constants : (p.seed φ B).setup.C = p.readout.C ∧ (p.seed φ B).δ = p.readout.δ ∧
    (p.seed φ B).M = 24 ∧ (p.seed φ B).g = β ∧ (p.scheme φ B).H = 104 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem width : 0 ≤ (p.scheme φ B).width.B :=
  le_trans (by norm_num) (p.scheme φ B).width.wide

def candidate (d : Direct.List) (n : ℕ) : Method (p.seed φ B).setup :=
  method (p.width φ B) d n (p.scheme φ B)

theorem candidate_price (d : Direct.List) (n : ℕ) :
    Gauge.crudePrice (p.candidate φ B d n) = Gauge.crudePrice (p.base φ) :=
  slide_price p.positive p.tiny (p.base φ) (p.spread_pos φ B)

theorem candidate_ready (d : Direct.List) (n : ℕ) : (p.candidate φ B d n).ReadyBasis φ (2+1) B := by
  refine ⟨le_rfl,lt_add_one _,?_⟩
  intro w _ _ k y
  exact ((bank (p.width φ B) d n).list k).norm_le w y

theorem candidate_screen (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (d : Direct.List) (hB : 0 < B) (hT : TalentiSharpSobolev4) :
    ∀ᶠ n in atTop, Screens W φ (p.candidate φ B d n) 2 B
      (Gauge.crudePrice (p.candidate φ B d n) + 13) := by
  obtain ⟨K,hK,hu,h⟩ := capacity p.positive p.tiny
  exact finite_scores W φ (p.scheme φ B) (Gauge.crudePrice (p.scheme φ B) + 13)
    (L := 2) (by norm_num) hB hT hK hu (reduced_margin h) (p.width φ B) d

end Parameters
end Critical.Shield.Alarm.Selection

