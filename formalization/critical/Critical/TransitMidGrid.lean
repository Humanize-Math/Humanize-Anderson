import Critical.TransitMidPulse
import Critical.TransitMidRow
import Critical.AnnulusStrongGrid

/-! A physical tangent at fixed cutoff is a zero time column of the
forward map. The same noise transport and measured block as for a moving
cutoff can therefore be used on a lifted path. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMidGridInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent Tangent.Match Lifts
variable [StandardBorelSpace Ω] [Nonempty Ω]

def fixedColumn (a g : ℝ) (v : State) : Tangent.Match.Velocity MatrixData :=
  (0,-v.1*a^2,-v.2.1*(2*g),-v.2.2)

theorem fixedColumn_eq {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (v : State) :
    forward a g (fixedColumn a g v) = -((0,v,0) : Input) := by
  apply Prod.ext (by rfl)
  apply Prod.ext _ (by change (0:State) = -0; rw [neg_zero])
  exact Prod.ext (mul_div_cancel_right₀ _ (pow_ne_zero _ ha.ne'))
    (Prod.ext (mul_div_cancel_right₀ _ (by positivity : 2*g ≠ 0)) rfl)

namespace Shot
def FixedBlock (p : s.Shot y) (h : s.Room w) (v : State) : Prop :=
  ∃ (a : ℝ) (_ : 0 < a) (Γ I : Type) (_ : MeasurableSpace Γ)
    (d : h.GridMotion (s.grid.firstFace y) Γ I),
    p.blockNorm h a (fixedColumn a w.2.1.2.1 v) (d.response (s.grid.firstFace y)) ≤
      ENNReal.ofReal (Real.exp (-(8000000*β)*A))

theorem fixed_blocks (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State} {y : ℝ} {v : State},
      s.FreeLevel x → ∀ (p : s.Shot y) (h : s.Room (-A,x,0)), p.FixedBlock h v →
        p.MidMotion h (0,v,0) := by
  have ht : Tendsto (fun n : ℝ => Real.exp (-n)*φ.radius) atTop (𝓝 0) := by
    simpa only [zero_mul,Function.comp_def] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const φ.radius
  filter_upwards [Room.GridMotion.transport W φ m B,
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),eventually_ge_atTop (1:ℝ)]
    with A hs he ha
  rintro s x y v hf p h ⟨a,h₀,Γ,I,mi,d,hd⟩
  have hε : h.data.i.ε * φ.radius < 1/2 := by
    rw [Room.data,record_scale]
    change Real.exp (- - -A)*φ.radius < _
    rwa [neg_neg]
  have hg : 0 < x.2.1 := by
    have hu := Real.pi_pos.trans_le h.inside.strength.1
    exact pos_of_mul_pos_left hu (Real.sqrt_nonneg _)
  have hc := fixedColumn_eq h₀ hg v
  refine ⟨_,_,(hs h p hε d).2.1,?_,(Real.exp_pos _).le,le_rfl⟩
  exact p.aligned_points h hf.around hc (d.strong ha p.bound) (Real.exp_pos _).le hd

end Shot
end Gauge
end Critical.Shield.Method.Vary
