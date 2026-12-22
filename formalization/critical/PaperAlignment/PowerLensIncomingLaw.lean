import PaperAlignment.PowerLensIncomingSupport
import PaperAlignment.PowerCrudeFreeGrid
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensIncomingLawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces

open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot

variable {K₀ : ℝ}

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}

variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}


open scoped ProbabilityTheory

variable [HeatRatio]
set_option maxHeartbeats 2200000

/-- For every trial and every annular index, the actual t/16 rows satisfy
both incoming conditions. The spatial approximants see precisely the finite
levels available at the start of each row. -/
theorem T_supp_internal_all_rows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (K₀ : ℝ) (hK : 2 ≤ K₀) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000 →
        ∀ {M C : ℝ}, 0 < M → 0 ≤ C →
        ∃ (D τ : ℝ), 0 ≤ D ∧ 0 < τ ∧
        ∀ᶠ N in atTop, ∀ {A : ℝ} {x₀ : State} {s : Gauge W φ m B A},
          N ≤ A → A ≤ 2*N → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) →
          ∃ d : Board s (-A,x₀,0) N θ M,
          d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
          ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) {a₁ b₁ : ℝ},
            |a₁| ≤ N → |b₁| ≤ (2+C)*(x₀.2.1^2)^2 → ∀ x : TangentV,
          let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
          let H := trialInput x₀.2.1 N x
          let Q := d.paperMajor X H k
          d.PrefixRawIncoming (by norm_num : (0:ℝ) < 1/16) hk X D τ K₀ Q H ∧
          d.ShortIncoming (by norm_num : (0:ℝ) < 1/16) hk X D τ K₀ Q H ∧
          d.RawIncoming hk X D τ K₀ Q H := by
  have hlow : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/100000000 :=
    nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100000000))
  filter_upwards [T_supp_trial_orders W φ K₀ hK,hlow] with β hp hβ
  filter_upwards [hp] with B hp
  obtain ⟨q,m,hM,he⟩ := hp
  refine ⟨q,m,hM,?_⟩
  filter_upwards [he] with R he
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with J he hJ
  intro θ hθ ht M C hm hc
  obtain ⟨a,τ,ht',he⟩ := he hθ M
  refine ⟨2*(a:ℝ)+2,τ,by positivity,ht',?_⟩
  filter_upwards [he 0 0,free_board_exists W φ m B hβ
    (by positivity : 0 < 2*J) hθ ht hm,Tangent.Radii.regime hc hθ ht,
    eventually_ge_atTop (2:ℝ), Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))]
    with N he hboard hreg hn hN
  intro A x₀ s ha hb hx hrun
  obtain ⟨d,hgood⟩ := hboard (s:=s) ha hb hx
  have hfilter : d.FilteredAtEnd := ⟨Set.univ,by rw [Set.inter_univ]; exact hgood,permitted_univ m A P⟩
  refine ⟨d,hgood,?_⟩
  intro k hk a₁ b₁ h₁ h₂ x X H Q
  obtain ⟨hw,hg,hq⟩ := d.earlier_board_strength hx
  have hX := d.trial_budget_origin hw hreg hg hq h₁ h₂ x
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right hX.nn (pow_pos s.pos 6)
  let r := Tangent.Radii.radius N A θ k
  have hr : Real.exp (Real.log r) = r := Real.exp_log (d.fit.pos hk.le)
  have h₃ : Real.exp (Real.log r) ≤ Tangent.Radii.radius N A θ (k+1) :=
    hr.le.trans (d.fit.site_le hreg (Nat.le_succ k) hk)
  let e := s.scheduled d.fit d.small hk.le
  have hp : d.JumpPaper e X k a H K₀ τ := (he d hreg hx hrun hfilter hk (Real.log r) hr.symm.le h₃ e h₁ h₂ x).1
  have hu := d.internal_price hk X hn hN hK hH hp
  have hv := d.short_incoming_transfer (by norm_num : (0:ℝ) < 1/16) hk X hreg hu
  refine ⟨hu,hv,?_,?_⟩
  · intro u hu' p hd
    rw [←d.internal_source hk X p]
    exact hv.far u hu' p hd
  intro u hu' p hd
  rw [←d.internal_source hk X p]
  exact hv.approx u hu' p hd

end Board
end Gauge
end Critical.Shield.Method.Vary
end
