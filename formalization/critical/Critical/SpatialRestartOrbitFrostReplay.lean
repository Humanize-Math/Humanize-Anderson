import Critical.SpatialRestartOrbitNet

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostReplayInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Meter.Trace.Growth



open VaryMatrix
open scoped ContinuousMap

namespace Room
variable {s} (h : s.Room (-N,x,0)) {x' : State} (h' : s.Room (-N,x',0)) {n l : ℕ}

local notation "Tape₀" => Critical.Shield.Method.Tape

local notation "τₗ" => s.grid.t (l+1)
local notation "δ₀" => 10*q.setup.δ
local notation "par" => fun x : State => ((-N,x,0) : ℝ × State × State)


variable {X E : ℝ}
local notation "w₀" => Real.sqrt (s.grid.t (n+1))
local notation "g₀" => gateRate m switch_exists.choose


theorem desk_entry (hl : l = n ∨ l = n+1) (z : ℕ → Ω) :
    (s.gridPhase l x).V z = (h.play n l).V (m.restoredTape W φ h.data.i s.grid n z) := by
  rcases hl with rfl | rfl
  · exact (h.desk_pre _ _).symm
  exact (h.desk_post _ _).symm

theorem desk_frost_cost (hn : n < s.grid.k) (hl : l = n ∧ l = 0 ∨ l = n+1)
    (z : Tape₀ n) {w : ℝ} (hw : s.grid.t l ≤ w^2) (hw₀ : 0 < w)
    (p : h.ReplayStep h' n X u) (he : 0 < E) (he' : E ≤ 1/X^3) :
    Decay.Prepared (((E*u⁻¹:ℝ):ℂ) • ((h'.play n l).V z - (h.play n l).V z)) w heatCost := by
  rcases hl with ⟨_,rfl⟩|rfl
  · have hb : 0 ≤ heatCost := by unfold heatCost; positivity
    suffices h₀ : Decay.Prepared (((E*u⁻¹:ℝ):ℂ) • ((h'.play n 0).V z -
        (h.play n 0).V z)) w 0 from fun {_ _} g hg => h₀.mono hb g hg
    apply Decay.Prepared.locality
    intro ψ a
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,map_smul,map_sub]
    exact congrArg (((E*u⁻¹:ℝ):ℂ) • ·) (congrArg₂ (· - ·)
      (base_commutes h'.data.i B h'.data.c h'.data.kinetic n z (unitTorusExponentialWeight ψ) a)
      (base_commutes h.data.i B h.data.c h.data.kinetic n z (unitTorusExponentialWeight ψ) a))
  have hs : w₀ ≤ w := (Real.sqrt_le_iff.mpr ⟨hw₀.le,hw⟩)
  intro ψ k g hg
  exact p.shifted_cost hn (le_refl _) z he he' g
    ((mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) g.nonneg)).trans hg)

theorem desk_frost_pair (hn : n < s.grid.k) (hl : l = n ∧ l = 0 ∨ l = n+1)
    (p₀ : s.Shot y) (hi : l = s.grid.firstFace y)
    (hx₀ : Inside N x) (hx₁ : Inside N x')
    (hx : ‖kinetic x‖ ≤ β/1024) (hx' : ‖kinetic x'‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/1024)
    (hd : 1/(β/2/2) ≤ X) (hV : q.setup.potential/s.startTime ≤ X)
    (hu : Real.sqrt (radiusTime y) ≤ 1) (hπ : 2*Real.pi*Real.sqrt (radiusTime y) ≤ 1)
    (p : h.ReplayStep h' n X u)
    (hk : ∀ i j, |u⁻¹| * |G x' i j-G x i j| ≤ 2) :
    Meter.ReplayPair (s.gridPhase l x) (s.gridPhase l x') h.data.G h'.data.G a 0
      (Real.sqrt (radiusTime y)) (radiusTime y) (β/2) heatCost X u := by
  have hl' : l = n ∨ l = n+1 := hl.imp And.left id
  have hln : l ≤ n+1 := by omega
  have ht : 0 < radiusTime y := by unfold radiusTime; positivity
  have hw := Real.sqrt_pos.mpr ht
  have ht' := (Real.sq_sqrt ht.le).symm
  have ht₀ : RealAxis.HeatSymbol.time (-y) = radiusTime y := by
    rw [RealAxis.HeatSymbol.time,neg_neg]; rfl
  subst l
  have hg := (p₀.gap_prefix s hx₀ hx ha).origin
  have hg' := (p₀.gap_prefix s hx₁ hx' ha).origin
  rw [ht₀] at hg hg'
  refine ⟨p.large,half_pos q.beta,hd,hw,hu,hπ,ht'.le,p.pos,p.short,h.cube,?_,h'.cube,
    h.principal_gridPhase _,h'.principal_gridPhase _,?_,?_,?_,?_,?_,?_,
    ha.trans (by linarith only [q.short]),by simp,hg,by simpa only [smul_zero,add_zero] using hg',
    fun v _ _ => by simpa only [smul_zero,add_zero] using hg⟩
  · rw [h.point_eq.2.2]
    exact Trajectory.Body.cube x (hx.trans (by linarith only [q.short]))
  · rw [h.point_eq.2.2,h'.point_eq.2.2]; exact hk
  · intro z
    rw [h.desk_entry hl']
    exact ((h.desk_estimate hn _).1 _ hln).trans hV
  · intro z
    rw [abs_inv,abs_of_pos p.pos,inv_mul_le_iff₀ p.pos,mul_comm,
      h'.desk_entry hl',h.desk_entry hl',h'.desk_same h]
    exact p.history hn hln _
  · rw [h.gridPhase_eq]
    exact h.prior_prepared p₀.bound p₀.arc hw (ht₀.trans ht')
  · rw [h'.gridPhase_eq]
    exact h'.prior_prepared p₀.bound p₀.arc hw (ht₀.trans ht')
  intro v hv hv' z
  rw [h'.desk_entry hl',h.desk_entry hl',h'.desk_same h]
  exact h.desk_frost_cost h' hn hl _ ((s.grid.onArc p₀.bound p₀.arc).before.trans_eq
    (ht₀.trans ht')) hw p hv hv'

end Room
end Gauge
end Critical.Shield.Method.Vary

